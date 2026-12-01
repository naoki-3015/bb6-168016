Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 352). *)
Lemma NUM75X744 : 141784913 = 2 * 130094 + 141524725.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
