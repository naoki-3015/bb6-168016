Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s13432 : 2473368557 <= 3250700600.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s11757 : 2372075 + 2 <= 16370042.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
