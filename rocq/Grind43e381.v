Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 441). *)
Lemma NUM75X1328 : 82044265 = S 82044264.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
