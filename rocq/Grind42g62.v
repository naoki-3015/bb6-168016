(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74cz. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind42s Grind42g61.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE74cz : forall w,
  hsteps (HB [1165971; 597645; 236393; 142406; 19439; 3327; 1787; 109; 19; 0] 219027 1 3 (repeat (1, 2) 4617112 ++ (69440266, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [1165971; 597645; 236393; 142406; 19439; 3327; 1787; 109; 19; 0] 4836139 1 9234227 ((69440266, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  rewrite S74rcz1.
  rewrite S74rcz2.
  (* step 3031: M pop12 (4617112,) *)
  apply (pop12 4617112 [1165971; 597645; 236393; 142406; 19439; 3327; 1787; 109; 19; 0] 219027 3 ((69440266, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact S74rcz3.
Qed.

(* CASCADE74da: steps 3032-3087 of the CASCADE74 chain. *)
