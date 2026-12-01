Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 269). *)
Lemma NUM74X554 : 41945310 = S 41945309.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
