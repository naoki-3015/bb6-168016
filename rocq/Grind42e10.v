Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 107). *)
Lemma NUM74X981 : 1237775647 = 1237775649 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
