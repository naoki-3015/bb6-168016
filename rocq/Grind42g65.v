(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74dg. *)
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
               Grind42g64.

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

Lemma CASCADE74dg : forall w,
  hsteps (HB [84419; 47831; 8039; 5857; 1227; 640; 19; 0] 19107 1 3 (repeat (1, 2) 236393 ++ (124857, 2) :: (1, 1) :: repeat (1, 2) 1165971 ++ (2504195, 2) :: (1, 1) :: repeat (1, 2) 9234228 ++ (50971808, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [84419; 47831; 8039; 5857; 1227; 640; 19; 0] 255500 1 472789 ((124857, 2) :: (1, 1) :: repeat (1, 2) 1165971 ++ (2504195, 2) :: (1, 1) :: repeat (1, 2) 9234228 ++ (50971808, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 255500 with (19107 + 236393)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 472789 with (3 + 2 * 236393)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3368: M pop12 (236393,) *)
  apply (pop12 236393 [84419; 47831; 8039; 5857; 1227; 640; 19; 0] 19107 3 ((124857, 2) :: (1, 1) :: repeat (1, 2) 1165971 ++ (2504195, 2) :: (1, 1) :: repeat (1, 2) 9234228 ++ (50971808, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74dh: steps 3369-3374 of the CASCADE74 chain. *)
