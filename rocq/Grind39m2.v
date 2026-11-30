Require Import Arith Lia.
Require Import Grind39h.
Lemma P71s767 : 26232447060 <= 26923062599.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P71s342 : 22875955 <= 25357324.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
