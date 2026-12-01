Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 268). *)
Lemma NUM74X552 : 41945310 = 2 * 20972653 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
