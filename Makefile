export SOURCE_DATE_EPOCH = 1795737600
export FORCE_SOURCE_DATE = 1

TEX = m0n_forgetful_rigidity.tex
PDF = m0n_forgetful_rigidity.pdf
PYTHON ?= python3

.PHONY: all verify check warnings clean distclean

all: $(PDF)

$(PDF): $(TEX) reader-annotations.tex
	pdflatex -interaction=nonstopmode -halt-on-error $(TEX)
	pdflatex -interaction=nonstopmode -halt-on-error $(TEX)
	pdflatex -interaction=nonstopmode -halt-on-error $(TEX)

verify:
	cd verification && sha256sum -c SHA256SUMS
	cd verification && $(PYTHON) bol_web_census.py --check bol_web_census.json
	cd verification && $(PYTHON) g5_ten_clique_and_boundary.py --check g5_ten_clique_and_boundary.json
	cd verification && $(PYTHON) m0n_boundary_and_hierarchy.py --check m0n_boundary_and_hierarchy.json
	cd verification && $(PYTHON) m0n_recognizer_and_f8.py --check m0n_recognizer_and_f8.json

warnings: $(PDF)
	@if grep -En 'LaTeX Warning|Package .* Warning|undefined references|Citation .* undefined' m0n_forgetful_rigidity.log; then \
		exit 1; \
	fi

check: verify $(PDF) warnings

clean:
	rm -f *.aux *.log *.out

distclean: clean
	rm -f $(PDF)
