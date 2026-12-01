Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 378). *)
Lemma NUM75X1465 : 137595092 = 137595094 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
