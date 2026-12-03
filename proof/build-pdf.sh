#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
pandoc baur-draisma-de-graaf-proof.md \
  --from=markdown+gfm_auto_identifiers --pdf-engine=xelatex \
  --variable 'title-meta=A computer-assisted proof of the Baur–Draisma–de Graaf dimension formula' \
  --variable papersize=a4 --variable geometry:margin=26mm \
  --variable mainfont='DejaVu Serif' --variable sansfont='DejaVu Sans' \
  --variable monofont='DejaVu Sans Mono' --variable mathfont='Latin Modern Math' \
  --variable colorlinks=true --variable urlcolor=blue \
  --include-in-header=pdf-header.tex --lua-filter=pdf-links.lua \
  --output baur-draisma-de-graaf-proof.pdf
