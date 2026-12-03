(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78jp. *)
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
               Grind46g173.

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

Lemma CASCADE78jp : forall w,
  hsteps (HB [89197; 45274; 3739; 527; 273; 75; 41; 14; 5] 50177 1 3 (repeat (1, 2) 317224 ++ (4095995, 2) :: (1, 1) :: repeat (1, 2) 10395498 ++ (3633242, 2) :: (1, 1) :: repeat (1, 2) 57600832 ++ (562367698, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [89197; 45274; 3739; 527; 273; 75; 41; 14; 5] 367401 1 634451 ((4095995, 2) :: (1, 1) :: repeat (1, 2) 10395498 ++ (3633242, 2) :: (1, 1) :: repeat (1, 2) 57600832 ++ (562367698, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 367401 with (50177 + 317224)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 634451 with (3 + 2 * 317224)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 7529: M pop12 (317224,) *)
  apply (pop12 317224 [89197; 45274; 3739; 527; 273; 75; 41; 14; 5] 50177 3 ((4095995, 2) :: (1, 1) :: repeat (1, 2) 10395498 ++ (3633242, 2) :: (1, 1) :: repeat (1, 2) 57600832 ++ (562367698, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78jq: steps 7530-7585 of the CASCADE78 chain. *)
