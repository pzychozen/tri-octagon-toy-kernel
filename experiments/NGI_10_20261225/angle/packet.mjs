// One 625-word six-window frame. Retain zero exactly and reserve 622..624.
export function pack(x,ask) {
  if (!(Math.abs(x)<=1) || typeof ask!=='boolean') throw RangeError('invalid offer')
  return 2*Math.round(155*(1+x))+Number(ask)
}
export function unpack(word) {
  if (!Number.isInteger(word)||word<0||word>621) return null
  return {x:Math.floor(word/2)/155-1,ask:Boolean(word%2)}
}
