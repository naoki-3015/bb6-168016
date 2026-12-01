Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 112). *)
Lemma NUM74X586 : 1205050682 = 1205050684 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
