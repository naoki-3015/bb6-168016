Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 185). *)
Lemma NUM74X592 : 169250161 = 2 * 41945309 + 85359543.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
