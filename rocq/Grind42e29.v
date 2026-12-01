Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 124). *)
Lemma NUM74X678 : 1026216146 = 1026216148 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
