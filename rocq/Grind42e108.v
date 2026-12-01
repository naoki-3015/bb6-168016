Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 196). *)
Lemma NUM74X570 : 141986624 = 141986626 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
