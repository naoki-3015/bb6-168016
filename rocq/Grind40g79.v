(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72eb. *)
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
               Grind40g78.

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

Lemma CASCADE72eb : forall w,
  hsteps (HB [14232; 4859; 2959; 421; 266; 40; 14; 5] 27098 1 39459 (repeat (1, 2) 110903 ++ (189675, 2) :: (1, 1) :: repeat (1, 2) 784267 ++ (8309534, 2) :: (1, 1) :: repeat (1, 2) 19209158 ++ (2644276, 2) :: (1, 1) :: repeat (1, 2) 550461480 ++ (2444598865, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [14232; 4859; 2959; 421; 266; 40; 14; 5] 138001 1 261265 ((189675, 2) :: (1, 1) :: repeat (1, 2) 784267 ++ (8309534, 2) :: (1, 1) :: repeat (1, 2) 19209158 ++ (2644276, 2) :: (1, 1) :: repeat (1, 2) 550461480 ++ (2444598865, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 138001 with (27098 + 110903)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 261265 with (39459 + 2 * 110903)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3799: M pop12 (110903,) *)
  apply (pop12 110903 [14232; 4859; 2959; 421; 266; 40; 14; 5] 27098 39459 ((189675, 2) :: (1, 1) :: repeat (1, 2) 784267 ++ (8309534, 2) :: (1, 1) :: repeat (1, 2) 19209158 ++ (2644276, 2) :: (1, 1) :: repeat (1, 2) 550461480 ++ (2444598865, 2) :: (1, 1) :: repeat (1, 2) 5452135410 ++ (10840418230, 2) :: (1, 1) :: repeat (1, 2) 52464894125 ++ (216835587609, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72ec: steps 3800-3805 of the CASCADE72 chain. *)
