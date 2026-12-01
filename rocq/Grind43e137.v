Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 221). *)
Lemma NUM75X63 : 683346289 = 683346291 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
