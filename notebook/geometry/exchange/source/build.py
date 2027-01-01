from pathlib import Path
p=Path(__file__).resolve().parent
(p/'Where_45_Appears.html').write_text((p/'template.html').read_text(encoding='utf8').replace('@@DATA@@',(p/'motion.json').read_text()),encoding='utf8')
