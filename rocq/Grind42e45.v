Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 139). *)
Lemma NUM74X670 : 564155997 = S (S 564155995).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
