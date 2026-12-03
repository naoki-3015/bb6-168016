Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 897). *)
Lemma NUM78X753 : 95402475 = S (S 95402473).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
