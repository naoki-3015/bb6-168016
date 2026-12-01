Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 366). *)
Lemma NUM75X790 : 139949319 = 139949321 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
