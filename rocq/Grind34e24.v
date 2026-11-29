Require Import Arith Lia.

(* NUM66X factored numeral identities (chunk 30). *)
Lemma NUM66X247 : 203670309 = 203670311 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
