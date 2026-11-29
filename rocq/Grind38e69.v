Require Import Arith Lia.

(* NUM70X factored numeral identities (chunk 71). *)
Lemma NUM70X374 : 145219794 = 145219796 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
