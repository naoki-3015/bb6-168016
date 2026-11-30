Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 147). *)
Lemma NUM72X1290 : 416140762 = S 416140761.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
