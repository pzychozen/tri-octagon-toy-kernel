$ROOT = "outputs_dt_optional_suite"
$seed_lo = 0
$seed_hi = 99

# keep total time fixed: T = dt * steps = 1000
$dt_steps = @(
  @{dt=0.1;   steps=10000},
  @{dt=0.05;  steps=20000},
  @{dt=0.025; steps=40000}
)

# gap width sensitivity (baseline 30)
$gaps = @(24, 30, 36)

# coherence mins when coherence is ON
$coh_mins = @(0.8, 1.0, 1.2)

# fixed model knobs
$lambda_phase = 0.05
$eps = 0.05
$g = 0.2
$log_stride = 1

New-Item -ItemType Directory -Force -Path $ROOT | Out-Null

foreach ($ds in $dt_steps) {
  $dt = $ds.dt
  $steps = $ds.steps

  foreach ($gap in $gaps) {

    # --- coherence OFF ---
    $outdir = Join-Path $ROOT ("dt_{0}_steps_{1}_gap_{2}_coh_OFF" -f ($dt -replace "\.","p"), $steps, $gap)
    New-Item -ItemType Directory -Force -Path $outdir | Out-Null

    python run_unified_diagnostics.py `
      --outdir $outdir `
      --seed_lo $seed_lo --seed_hi $seed_hi `
      --dt $dt --steps $steps `
      --eps $eps --g $g `
      --lambda_phase $lambda_phase `
      --gap_width_deg $gap `
      --log_stride $log_stride

    # --- coherence ON ---
    foreach ($cmin in $coh_mins) {
      $outdir = Join-Path $ROOT ("dt_{0}_steps_{1}_gap_{2}_coh_ON_cmin_{3}" -f ($dt -replace "\.","p"), $steps, $gap, ($cmin -replace "\.","p"))
      New-Item -ItemType Directory -Force -Path $outdir | Out-Null

      python run_unified_diagnostics.py `
        --outdir $outdir `
        --seed_lo $seed_lo --seed_hi $seed_hi `
        --dt $dt --steps $steps `
        --eps $eps --g $g `
        --lambda_phase $lambda_phase `
        --gap_width_deg $gap `
        --require_coherence --coherence_min $cmin `
        --log_stride $log_stride
    }
  }
}
