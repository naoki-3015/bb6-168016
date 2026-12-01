Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 320). *)
Lemma NUM75X696 : 187773702 = 187773703 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
