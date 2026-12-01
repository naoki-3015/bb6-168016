(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74cv. *)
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
               Grind42g57.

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

Lemma CASCADE74cv : forall w,
  hsteps (HB [19439; 3327; 1787; 109; 19; 0] 28080 1 7741 (repeat (1, 2) 114326 ++ (14662, 2) :: (1, 1) :: repeat (1, 2) 582984 ++ (219028, 2) :: (1, 1) :: repeat (1, 2) 4617112 ++ (69440266, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [19439; 3327; 1787; 109; 19; 0] 142406 1 236393 ((14662, 2) :: (1, 1) :: repeat (1, 2) 582984 ++ (219028, 2) :: (1, 1) :: repeat (1, 2) 4617112 ++ (69440266, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  replace 142406 with (28080 + 114326)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 236393 with (7741 + 2 * 114326)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3015: M pop12 (114326,) *)
  apply (pop12 114326 [19439; 3327; 1787; 109; 19; 0] 28080 7741 ((14662, 2) :: (1, 1) :: repeat (1, 2) 582984 ++ (219028, 2) :: (1, 1) :: repeat (1, 2) 4617112 ++ (69440266, 2) :: (1, 1) :: repeat (1, 2) 160223670 ++ (141986630, 2) :: (1, 1) :: repeat (1, 2) 1063064057 ++ (5278472388, 2) :: (1, 1) :: repeat (1, 2) 11736964962 ++ (122078095007, 2) :: (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); closearith.
Qed.

(* CASCADE74cw: steps 3016-3022 of the CASCADE74 chain. *)
