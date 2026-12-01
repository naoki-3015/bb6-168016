Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 337). *)
Lemma NUM75X67 : 150955746 = 150955748 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
