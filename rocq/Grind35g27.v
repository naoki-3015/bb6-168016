(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67al. *)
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
               Grind35g26.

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

Lemma CASCADE67al : forall w,
  hsteps (HB [546; 91; 49; 14; 5] 750 1 325 (repeat (1, 2) 99108 ++ (922218, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [546; 91; 49; 14; 5] 99858 1 198541 ((922218, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 99858 with (750 + 99108)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 198541 with (325 + 2 * 99108)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 865: M pop12 (99108,) *)
  apply (pop12 99108 [546; 91; 49; 14; 5] 750 325 ((922218, 2) :: (1, 1) :: repeat (1, 2) 2209254 ++ (8823503, 2) :: (1, 1) :: repeat (1, 2) 31111174 ++ (777219231, 2) :: (1, 1) :: repeat (1, 2) 1725072764 ++ (1426706678, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67am: steps 866-921 of the CASCADE67 chain. *)
