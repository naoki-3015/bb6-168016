Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 1). *)
Lemma NUM65X2 : 1714721268 = 1714721270 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM65X7 : 37351354 = S 37351353.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
