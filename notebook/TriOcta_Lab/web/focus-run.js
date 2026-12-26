// Read-only projection of the recorded Ω triad. No geometry or kernel writes.
const finite = x => Number.isFinite(x) ? x : null
const capped = x => Math.min(1, Math.max(0, x))
const channels = [0, 1, 2]
const directions = ['Z_macro', 'Z_chiral', 'Z_vec']

// v40/reference_core._unit drops vectors shorter than this. A displayed zero
// in that case is a sentinel, not evidence that two directions agree.
const unitFloor = 1e-12

export function reading(series, i) {
  const index = Number.isSafeInteger(i) && i >= 0 ? i : null
  const value = key => index === null ? null : finite(series?.[key]?.[index])
  const triplet = key => channels.map(j => value(key + j))
  const magnitudes = triplet('mag')
  const angles = triplet('arg')
  const macro = value('dot_vec_macro'), chiral = value('dot_vec_chiral')
  const delta = value('delta')
  const deltaValid = [macro, chiral, delta].every(Number.isFinite) &&
    directions.every(key => {
      const v = triplet(key)
      return v.every(Number.isFinite) && Math.hypot(...v) >= unitFloor
    })

  const scale = Math.max(...magnitudes)
  const valid = scale > 0 && magnitudes.every(x => x !== null && x >= 0) &&
    angles.every(Number.isFinite)
  let alignment = null, imbalance = null, commonShare = null, residualShare = null
  if (valid) {
    // Both ratios are homogeneous. Avoid squaring or adding unscaled inputs.
    const weights = magnitudes.map(x => x / scale)
    const [a, b, c] = weights, total = a + b + c
    const re = weights.map((w,j) => w * Math.cos(angles[j]))
    const im = weights.map((w,j) => w * Math.sin(angles[j]))
    const sum = v => v[0] + v[1] + v[2]
    alignment = capped(Math.hypot(sum(re), sum(im)) / total)
    // Equivalent to the resultant on the three fixed 120° bearings.
    // This symmetric form gives an exact zero for equal recorded magnitudes.
    imbalance = capped(Math.hypot(a - b, b - c, c - a) / (Math.SQRT2 * total))
    commonShare = alignment ** 2 / (1 + 2 * imbalance ** 2)
    // Compute the transverse share directly to avoid cancellation near lock.
    const spread = ([x,y,z]) => (x-y)**2 + (y-z)**2 + (z-x)**2
    residualShare = capped((spread(re) + spread(im)) / (3 * (a*a + b*b + c*c)))
  }
  return {index, t:value('t'), magnitudes, angles, alignment, imbalance,
    commonShare, residualShare, valid, delta, deltaValid, macro, chiral, coherence:value('coherence')}
}

export function scan(series, {minAlignment = .99, maxImbalance = .05, maxDelta = .05} = {}) {
  const thresholds = {minAlignment, maxImbalance, maxDelta}
  if (![minAlignment, maxImbalance, maxDelta].every(x => Number.isFinite(x) && x >= 0) ||
      minAlignment > 1 || maxImbalance > 1 || maxDelta > 2)
    throw RangeError('Alignment and imbalance must be in [0,1] and the Δ tolerance in [0,2].')
  const examples = {all:null, alignedOnly:null, balancedOnly:null, nearOnly:null,
    alignedUnbalanced:null, balancedUnaligned:null, bothFar:null, nearUnbalanced:null}
  const out = {total:series?.t?.length ?? series?.mag0?.length ?? 0,
    valid:0, deltaValid:0, aligned:0, balanced:0, nearDelta:0, both:0, all:0,
    peakImbalance:null, best:null, peakShare:null, weakestShare:null, examples, thresholds}
  for (let i = 0; i < out.total; i++) {
    const r = reading(series, i)
    const near = r.deltaValid && Math.abs(r.delta) <= maxDelta
    if (r.deltaValid) out.deltaValid++
    if (near) out.nearDelta++
    if (!r.valid) continue
    out.valid++
    if (!out.peakShare || r.commonShare > out.peakShare.commonShare) out.peakShare = r
    if (!out.weakestShare || r.commonShare < out.weakestShare.commonShare) out.weakestShare = r
    const aligned = r.alignment >= minAlignment, balanced = r.imbalance <= maxImbalance
    if (aligned) {
      out.aligned++
      if (!out.best || r.imbalance < out.best.imbalance) out.best = r
      if (!out.peakImbalance || r.imbalance > out.peakImbalance.imbalance) out.peakImbalance = r
    }
    if (balanced) out.balanced++
    if (aligned && balanced) out.both++
    if (aligned && !balanced) examples.alignedUnbalanced ??= r
    if (balanced && !aligned) examples.balancedUnaligned ??= r
    if (!r.deltaValid) continue
    if (near && !balanced) examples.nearUnbalanced ??= r
    if (near && aligned && balanced) {
      out.all++
      examples.all ??= r
    } else if (near && !aligned && !balanced) examples.nearOnly ??= r
    else if (!near && aligned && !balanced) examples.alignedOnly ??= r
    else if (!near && !aligned && balanced) examples.balancedOnly ??= r
    else if (!near && aligned && balanced) examples.bothFar ??= r
  }
  return out
}
