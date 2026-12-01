(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75rj. *)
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
               Grind43g287.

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

Lemma CASCADE75rj : forall w,
  hsteps (HB [154631; 23943; 6201; 3502; 921; 608; 83; 33; 19; 0] 244108 1 77754 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 592648 ++ (1457524, 2) :: (1, 1) :: repeat (1, 2) 7330900 ++ (19265782, 2) :: (1, 1) :: repeat (1, 2) 75969823 ++ (247732365, 2) :: (1, 1) :: repeat (1, 2) 4305717146 ++ (24093010478, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [154631; 23943; 6201; 3502; 921; 608; 83; 33; 19; 0] 244109 1 77756 ((1, 1) :: repeat (1, 2) 592648 ++ (1457524, 2) :: (1, 1) :: repeat (1, 2) 7330900 ++ (19265782, 2) :: (1, 1) :: repeat (1, 2) 75969823 ++ (247732365, 2) :: (1, 1) :: repeat (1, 2) 4305717146 ++ (24093010478, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 244109 with (244108 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 77756 with (77754 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 13699: M pop12 (1,) *)
  apply (pop12 1 [154631; 23943; 6201; 3502; 921; 608; 83; 33; 19; 0] 244108 77754 ((1, 1) :: repeat (1, 2) 592648 ++ (1457524, 2) :: (1, 1) :: repeat (1, 2) 7330900 ++ (19265782, 2) :: (1, 1) :: repeat (1, 2) 75969823 ++ (247732365, 2) :: (1, 1) :: repeat (1, 2) 4305717146 ++ (24093010478, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75rk: steps 13700-13700 of the CASCADE75 chain. *)
