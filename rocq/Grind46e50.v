Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1042). *)
Lemma NUM78X1742 : 53696701 = 53696703 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
