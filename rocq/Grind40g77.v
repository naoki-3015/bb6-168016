(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72dw. *)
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
               Grind40s Grind40g76.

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

Lemma CASCADE72dw : forall w,
  hsteps (HB [784267; 411483; 110903; 66553; 13547; 7768; 1111; 203; 125; 19; 0] 273493 1 3 (repeat (1, 2) 9604577 ++ (41062594, 2) :: (1, 1) :: repeat (1, 2) 550461480 ++ (2444598865, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [784267; 411483; 110903; 66553; 13547; 7768; 1111; 203; 125; 19; 0] 9878070 1 19209157 ((41062594, 2) :: (1, 1) :: repeat (1, 2) 550461480 ++ (2444598865, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  rewrite S72rdw1.
  rewrite S72rdw2.
  (* step 3627: M pop12 (9604577,) *)
  apply (pop12 9604577 [784267; 411483; 110903; 66553; 13547; 7768; 1111; 203; 125; 19; 0] 273493 3 ((41062594, 2) :: (1, 1) :: repeat (1, 2) 550461480 ++ (2444598865, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); exact S72rdw3.
Qed.

(* CASCADE72dx: steps 3628-3683 of the CASCADE72 chain. *)
