Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 653). *)
Lemma NUM78X1159 : 331964358 = 331964360 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
