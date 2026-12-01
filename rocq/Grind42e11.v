Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 108). *)
Lemma NUM74X982 : 1237775645 = 1237775647 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
