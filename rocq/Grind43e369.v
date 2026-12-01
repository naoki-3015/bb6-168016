Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 430). *)
Lemma NUM75X348 : 87470971 = 87470970 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
