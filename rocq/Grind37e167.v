Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 82). *)
Lemma NUM69X270 : 297317130 = 297317131 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
