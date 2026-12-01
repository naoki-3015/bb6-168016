(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75ry. *)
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
               Grind43g301.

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

Lemma CASCADE75ry : forall w,
  hsteps (HB [7858; 1845; 954; 407; 257; 35; 20; 0] 12406 1 11541 (repeat (1, 2) 154631 ++ (527494, 2) :: (1, 1) :: repeat (1, 2) 1263053 ++ (101497919, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [7858; 1845; 954; 407; 257; 35; 20; 0] 167037 1 320803 ((527494, 2) :: (1, 1) :: repeat (1, 2) 1263053 ++ (101497919, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 167037 with (12406 + 154631)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 320803 with (11541 + 2 * 154631)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 13837: M pop12 (154631,) *)
  apply (pop12 154631 [7858; 1845; 954; 407; 257; 35; 20; 0] 12406 11541 ((527494, 2) :: (1, 1) :: repeat (1, 2) 1263053 ++ (101497919, 2) :: (1, 1) :: repeat (1, 2) 205133014 ++ (3856919556, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75rz: steps 13838-13844 of the CASCADE75 chain. *)
