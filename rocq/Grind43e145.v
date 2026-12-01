Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 229). *)
Lemma NUM75X732 : 637309044 = 637309046 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
