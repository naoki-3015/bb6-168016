Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 30). *)
Lemma NUM71X12 : 735811765 = 2 * 83962873 + 567886019.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
