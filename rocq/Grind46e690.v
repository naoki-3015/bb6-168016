Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 636). *)
Lemma NUM78X1413 : 366381342 = 2 * 183190670 + 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
