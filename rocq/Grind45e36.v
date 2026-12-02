Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 7). *)
Lemma NUM77X36 : 7765314020468 = S 7765314020467.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
