{
  description = "Pinned toolchain for Combinatorial Rigidity of Forgetful-Map Graphs on M_{0,n}(F)";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  };

  outputs = { nixpkgs, ... }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" ];
      forAllSystems = nixpkgs.lib.genAttrs systems;
    in {
      devShells = forAllSystems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          tex = pkgs.texlive.combine {
            inherit (pkgs.texlive) scheme-small enumitem;
          };
          py = pkgs.python3.withPackages (p: [ p.sympy ]);
          base = with pkgs; [ py nauty gnumake tex git coreutils ];
        in {
          default = pkgs.mkShell { packages = base; };
          manuscript = pkgs.mkShell { packages = base; };
        });
    };
}
