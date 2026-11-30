Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 150). *)
Lemma NUM72X1284 : 416140760 = S 416140759.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
