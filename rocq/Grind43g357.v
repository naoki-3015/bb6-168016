(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75vl. *)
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
               Grind43g356.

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

Lemma CASCADE75vl : forall w,
  hsteps (HB [208322; 4320; 1583; 969; 151; 83; 33; 19; 0] 416364 1 719636 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 1569970 ++ (274690, 2) :: (1, 1) :: repeat (1, 2) 32869358 ++ (194588400, 2) :: (1, 1) :: repeat (1, 2) 422180662 ++ (3012558230, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [208322; 4320; 1583; 969; 151; 83; 33; 19; 0] 416365 1 719638 ((1, 1) :: repeat (1, 2) 1569970 ++ (274690, 2) :: (1, 1) :: repeat (1, 2) 32869358 ++ (194588400, 2) :: (1, 1) :: repeat (1, 2) 422180662 ++ (3012558230, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 416365 with (416364 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 719638 with (719636 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 16441: M pop12 (1,) *)
  apply (pop12 1 [208322; 4320; 1583; 969; 151; 83; 33; 19; 0] 416364 719636 ((1, 1) :: repeat (1, 2) 1569970 ++ (274690, 2) :: (1, 1) :: repeat (1, 2) 32869358 ++ (194588400, 2) :: (1, 1) :: repeat (1, 2) 422180662 ++ (3012558230, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75vm: steps 16442-16442 of the CASCADE75 chain. *)
