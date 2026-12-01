Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 323). *)
Lemma NUM75X1399 : 171492356 = S 171492355.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
