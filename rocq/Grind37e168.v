Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 83). *)
Lemma NUM69X272 : 297317130 = 2 * 148658563 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
