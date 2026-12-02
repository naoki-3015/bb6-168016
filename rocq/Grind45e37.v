Require Import Arith Lia.

(* NUM77X factored numeral identities (chunk 8). *)
Lemma NUM77X32 : 7765314020466 = 7765314020468 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
