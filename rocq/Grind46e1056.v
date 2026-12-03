Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 966). *)
Lemma NUM78X2198 : 67162347 = 2 * 15867315 + 35427717.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
