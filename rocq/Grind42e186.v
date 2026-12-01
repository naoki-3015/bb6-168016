Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 266). *)
Lemma NUM74X562 : 41945311 = S 41945310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
