# Fixed frames in the twelve-label space

The input map `B` is injective from the eight-dimensional input space to the twelve-dimensional term space `V`. The output map `C` is surjective from `V` to the eight-dimensional output space. `gale_twelve_term_completion_frames` chooses a complement to the image of `B` and a complement to the kernel of `C`. Rank and nullity give dimension four for the remaining coordinates in each frame.

The input frame is the equivalence `e` with `e (u,0) = B u`. The output frame is the equivalence `f` with `C (f (u,v)) = u`. In particular `f (0,v)` lies in the kernel of `C`. The hypotheses only involve the two fixed coefficient maps. These same frames can be used for every direction of a pencil.
