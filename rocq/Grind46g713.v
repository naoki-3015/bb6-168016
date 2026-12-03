(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78aps. *)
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
               Grind46g712.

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

Lemma CASCADE78aps : forall w,
  hsteps (HB [37922; 5945; 3233; 448; 101; 53; 0] 53006 1 17531 (repeat (1, 2) 561904 ++ (5237694, 2) :: (1, 1) :: repeat (1, 2) 12112955 ++ (7961047, 2) :: (1, 1) :: repeat (1, 2) 60678048 ++ (56802855, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [37922; 5945; 3233; 448; 101; 53; 0] 614910 1 1141339 ((5237694, 2) :: (1, 1) :: repeat (1, 2) 12112955 ++ (7961047, 2) :: (1, 1) :: repeat (1, 2) 60678048 ++ (56802855, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  replace 614910 with (53006 + 561904)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1141339 with (17531 + 2 * 561904)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 29622: M pop12 (561904,) *)
  apply (pop12 561904 [37922; 5945; 3233; 448; 101; 53; 0] 53006 17531 ((5237694, 2) :: (1, 1) :: repeat (1, 2) 12112955 ++ (7961047, 2) :: (1, 1) :: repeat (1, 2) 60678048 ++ (56802855, 2) :: (1, 1) :: repeat (1, 2) 563772798 ++ (11786831869, 2) :: (1, 1) :: repeat (1, 2) 26316019268 ++ (40285902844, 2) :: (1, 1) :: repeat (1, 2) 200934202143 ++ (163962161359, 2) :: (1, 1) :: repeat (1, 2) 1034906998331 ++ (2267416180156, 2) :: (1, 1) :: repeat (1, 2) 7838800057222 ++ (2935927024185, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78apt: steps 29623-29678 of the CASCADE78 chain. *)
