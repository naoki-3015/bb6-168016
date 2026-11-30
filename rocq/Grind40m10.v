Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s5195 : 5573511876 <= 7973379957.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P72u2151 : 1 <= 22573637.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
