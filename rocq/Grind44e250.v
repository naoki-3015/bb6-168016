Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 323). *)
Lemma NUM76X843 : 49603193 = 49603192 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
