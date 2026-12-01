Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 270). *)
Lemma NUM74X589 : 41945310 = S 41945309.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
