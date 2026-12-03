Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 582). *)
Lemma NUM78X3799 : 563772796 = 563772797 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
