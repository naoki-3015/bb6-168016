(* ================================================================= *)
(* Phase 75: CASCADE75 segments CASCADE75xz. *)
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
               Grind43g397.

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

Lemma CASCADE75xz : forall w,
  hsteps (HB [48259; 26097; 10405; 5572; 633; 103; 64; 5] 88031 1 3 (repeat (1, 2) 332880 ++ (38170, 2) :: (1, 1) :: repeat (1, 2) 1737332 ++ (5516527, 2) :: (1, 1) :: repeat (1, 2) 22793950 ++ (14631514, 2) :: (1, 1) :: repeat (1, 2) 141464003 ++ (202363611, 2) :: (1, 1) :: repeat (1, 2) 844361328 ++ (1323835572, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1)
         (HB [48259; 26097; 10405; 5572; 633; 103; 64; 5] 420911 1 665763 ((38170, 2) :: (1, 1) :: repeat (1, 2) 1737332 ++ (5516527, 2) :: (1, 1) :: repeat (1, 2) 22793950 ++ (14631514, 2) :: (1, 1) :: repeat (1, 2) 141464003 ++ (202363611, 2) :: (1, 1) :: repeat (1, 2) 844361328 ++ (1323835572, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1).
Proof.
  intro w.
  replace 420911 with (88031 + 332880)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 665763 with (3 + 2 * 332880)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 18329: M pop12 (332880,) *)
  apply (pop12 332880 [48259; 26097; 10405; 5572; 633; 103; 64; 5] 88031 3 ((38170, 2) :: (1, 1) :: repeat (1, 2) 1737332 ++ (5516527, 2) :: (1, 1) :: repeat (1, 2) 22793950 ++ (14631514, 2) :: (1, 1) :: repeat (1, 2) 141464003 ++ (202363611, 2) :: (1, 1) :: repeat (1, 2) 844361328 ++ (1323835572, 2) :: (1, 1) :: repeat (1, 2) 8859166660 ++ (6374677156, 2) :: (1, 1) :: repeat (1, 2) 53621566946 ++ (207115400734, 2) :: (1, 1) :: repeat (1, 2) 730765364386 ++ (319200171204, 2) :: (1, 1) :: repeat (1, 2) 4258174892344 ++ w) 1); closearith.
Qed.

(* CASCADE75ya: steps 18330-18336 of the CASCADE75 chain. *)
