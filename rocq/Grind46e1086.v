Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 993). *)
Lemma NUM78X4342 : 64470261 = 64470263 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
