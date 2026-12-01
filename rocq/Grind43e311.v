Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 379). *)
Lemma NUM75X1466 : 137595090 = 137595092 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
